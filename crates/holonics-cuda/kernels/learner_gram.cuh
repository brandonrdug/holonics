// Exact prepared material quadrance: sum_r,i,j D[r,i] M[i,j] D[r,j].
// Each product/reduction cell has disjoint output; levels are stream ordered.
// Magnitudes have a runtime limb extent derived from the complete input bound.
// No truncation, floating arithmetic, or fixed precision is admitted.
struct LearnerTerm { uint32_t a, b, c; };

__device__ void learner_multiply(const uint32_t* a, const uint32_t* b,
                                uint32_t* out, uint32_t limbs, uint32_t* status) {
    for (uint32_t k=0; k<limbs; ++k) out[k]=0;
    for (uint32_t i=0; i<limbs; ++i) {
        if (!a[i]) continue;
        uint64_t carry=0;
        for (uint32_t j=0; j<limbs-i; ++j) {
            uint64_t x=(uint64_t)a[i]*b[j]+out[i+j]+carry;
            out[i+j]=(uint32_t)x; carry=x>>32;
        }
        if (carry) atomicOr(status,1u);
        for (uint32_t j=limbs-i; j<limbs; ++j)
            if (b[j]) atomicOr(status,1u);
    }
}

extern "C" __global__ void hnn_learner_gram_products(
    const uint32_t* operands, const uint32_t* signs, const LearnerTerm* terms,
    uint32_t count, uint32_t limbs, uint32_t* products, uint32_t* scratch,
    uint32_t* product_signs, uint32_t* status
) {
    uint32_t t=blockIdx.x*blockDim.x+threadIdx.x;
    if (t>=count) return;
    LearnerTerm term=terms[t]; size_t width=limbs, at=(size_t)t*width;
    learner_multiply(operands+(size_t)term.a*width,
                     operands+(size_t)term.b*width, scratch+at,limbs,status);
    learner_multiply(scratch+at,operands+(size_t)term.c*width,
                     products+at,limbs,status);
    product_signs[t]=signs[term.a]^signs[term.b]^signs[term.c];
}

extern "C" __global__ void hnn_learner_gram_reduce(
    const uint32_t* in, const uint32_t* signs, uint32_t count, uint32_t limbs,
    uint32_t* out, uint32_t* out_signs, uint32_t* status
) {
    uint32_t t=blockIdx.x*blockDim.x+threadIdx.x;
    if (t>=count/2u+count%2u) return;
    size_t width=limbs; const uint32_t* a=in+(size_t)(2u*t)*width;
    uint32_t* result=out+(size_t)t*width;
    if (2u*t+1u==count) {
        for (uint32_t k=0;k<limbs;++k) result[k]=a[k];
        out_signs[t]=signs[2u*t]; return;
    }
    const uint32_t* b=a+width; uint32_t sa=signs[2u*t], sb=signs[2u*t+1u];
    if (sa==sb) {
        uint64_t carry=0;
        for (uint32_t k=0;k<limbs;++k) {
            uint64_t x=(uint64_t)a[k]+b[k]+carry;
            result[k]=(uint32_t)x; carry=x>>32;
        }
        if (carry) atomicOr(status,2u);
        out_signs[t]=sa;
    } else {
        int order=0;
        for (uint32_t k=limbs;k>0;--k)
            if (a[k-1]!=b[k-1]) { order=a[k-1]>b[k-1]?1:-1; break; }
        const uint32_t* hi=order>=0?a:b; const uint32_t* lo=order>=0?b:a;
        uint64_t borrow=0;
        for (uint32_t k=0;k<limbs;++k) {
            uint64_t sub=(uint64_t)lo[k]+borrow, x=hi[k];
            result[k]=(uint32_t)(x-sub); borrow=x<sub;
        }
        if (borrow) atomicOr(status,4u);
        out_signs[t]=order>=0?sa:sb;
    }
}

// Add one signed magnitude into a disjoint accumulator. The caller derives a
// limb extent covering the absolute sum of every dot-product prefix.
__device__ uint32_t learner_accumulate(uint32_t* acc, uint32_t sa,
    const uint32_t* value, uint32_t sb, uint32_t limbs, uint32_t* status) {
    if (sa==sb) {
        uint64_t carry=0;
        for (uint32_t k=0;k<limbs;++k) {
            uint64_t x=(uint64_t)acc[k]+value[k]+carry;
            acc[k]=(uint32_t)x; carry=x>>32;
        }
        if (carry) atomicOr(status,8u);
        return sa;
    }
    int order=0;
    for (uint32_t k=limbs;k>0;--k)
        if (acc[k-1]!=value[k-1]) {order=acc[k-1]>value[k-1]?1:-1;break;}
    uint64_t borrow=0;
    for (uint32_t k=0;k<limbs;++k) {
        uint64_t hi=order>=0?acc[k]:value[k], lo=order>=0?value[k]:acc[k];
        uint64_t sub=lo+borrow; acc[k]=(uint32_t)(hi-sub);borrow=hi<sub;
    }
    if (borrow) atomicOr(status,16u);
    return order>=0?sa:sb;
}

// Independent native coarsening candidates Q_e share immutable H. One thread
// owns a complete (candidate,row,column) dot product, including its ordered k
// sum. Candidates and output entries execute together; no device grid policy.
extern "C" __global__ void hnn_learner_chart_products(
    const uint32_t* operands, const uint32_t* signs, uint32_t width,
    uint32_t candidates, uint32_t limbs, uint32_t* values,
    uint32_t* scratch, uint32_t* value_signs, uint32_t* status
) {
    uint32_t cell=blockIdx.x*blockDim.x+threadIdx.x;
    size_t extent=(size_t)width*width, count=(size_t)candidates*extent;
    if (cell>=count) return;
    size_t base=(cell/extent)*extent, local=cell%extent;
    uint32_t i=(uint32_t)(local/width), j=(uint32_t)(local%width);
    uint32_t* acc=values+(size_t)cell*limbs;
    uint32_t* product=scratch+(size_t)cell*limbs;
    for (uint32_t k=0;k<limbs;++k) acc[k]=0;
    uint32_t orientation=0;
    for (uint32_t k=0;k<width;++k) {
        size_t a=base+(size_t)i*width+k, b=count+(size_t)k*width+j;
        learner_multiply(operands+a*limbs,operands+b*limbs,product,limbs,status);
        orientation=learner_accumulate(acc,orientation,product,signs[a]^signs[b],limbs,status);
    }
    value_signs[cell]=orientation;
}

// Exact certificate numerator max_i sum_j |2^shift I - QH|. Only this
// numerator crosses the bus; the native owner selects and rechecks its chart.
extern "C" __global__ void hnn_learner_chart_norms(
    const uint32_t* products, const uint32_t* signs, const uint32_t* shifts,
    uint32_t width, uint32_t candidates, uint32_t limbs,
    uint32_t* scratch, uint32_t* norms, uint32_t* status
) {
    uint32_t c=blockIdx.x*blockDim.x+threadIdx.x;
    if (c>=candidates) return;
    size_t extent=(size_t)width*width;
    uint32_t* residual=scratch+(size_t)c*2u*limbs;
    uint32_t* sum=residual+limbs; uint32_t* norm=norms+(size_t)c*limbs;
    for (uint32_t k=0;k<limbs;++k) norm[k]=0;
    for (uint32_t i=0;i<width;++i) {
        for (uint32_t k=0;k<limbs;++k) sum[k]=0;
        for (uint32_t j=0;j<width;++j) {
            size_t cell=(size_t)c*extent+(size_t)i*width+j;
            const uint32_t* product=products+cell*limbs;
            if (i==j) {
                for (uint32_t k=0;k<limbs;++k) residual[k]=0;
                uint32_t shift=shifts[c];
                if (shift/32u>=limbs) {atomicOr(status,32u);return;}
                residual[shift/32u]=1u<<(shift%32u);
                learner_accumulate(residual,0,product,signs[cell]^1u,limbs,status);
                learner_accumulate(sum,0,residual,0,limbs,status);
            } else learner_accumulate(sum,0,product,0,limbs,status);
        }
        int order=0;
        for (uint32_t k=limbs;k>0;--k)
            if (sum[k-1]!=norm[k-1]) {order=sum[k-1]>norm[k-1]?1:-1;break;}
        if (order>0) for (uint32_t k=0;k<limbs;++k) norm[k]=sum[k];
    }
}
