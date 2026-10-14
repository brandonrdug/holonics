// Exact physical-section arithmetic. Every level reads its already completed
// predecessors and writes disjoint cells. Stream order joins levels; no host
// numerical observation or mutable overlap occurs inside a section.
#pragma once

struct PhysicalRatio { ColumnInteger n,d; };
struct PhysicalOperation { uint32_t kind,a,b,out,region; };
struct PhysicalResult { uint32_t slot,region; };

__device__ __forceinline__ ColumnInteger physical_gcd(ColumnInteger a,ColumnInteger b) {
    a.negative=b.negative=0;
    if(a.overflow||b.overflow){a.overflow=1;return a;}
    while(!column_is_zero(b)) {
        ColumnInteger rem{}; auto q=column_divide(a,b,&rem);
        if(q.overflow){q.overflow=1;return q;}
        a=b;b=rem;
    }
    return a;
}
__device__ __forceinline__ ColumnInteger physical_exact_divide(ColumnInteger a,ColumnInteger b) {
    bool negative=a.negative!=b.negative;a.negative=b.negative=0;
    ColumnInteger rem{};auto q=column_divide(a,b,&rem);
    q.overflow|=!column_is_zero(rem);q.negative=negative&&!column_is_zero(q);return q;
}
__device__ __forceinline__ PhysicalRatio physical_normalize(PhysicalRatio x) {
    if(x.d.negative){x.d.negative=0;if(!column_is_zero(x.n))x.n.negative=!x.n.negative;}
    if(column_is_zero(x.d)||x.n.overflow||x.d.overflow){x.n.overflow=1;return x;}
    if(column_is_zero(x.n))return {column_zero(),column_u64(1)};
    auto g=physical_gcd(x.n,x.d);
    return {physical_exact_divide(x.n,g),physical_exact_divide(x.d,g)};
}
__device__ __forceinline__ PhysicalRatio physical_add(PhysicalRatio a,PhysicalRatio b) {
    // Cancel the common denominator before multiplication, and the common
    // numerator factor afterwards. An unrepresentable intermediate refuses.
    auto g=physical_gcd(a.d,b.d);
    auto ad=physical_exact_divide(a.d,g),bd=physical_exact_divide(b.d,g);
    auto n=column_add(column_mul(a.n,bd),column_mul(b.n,ad));
    auto h=physical_gcd(n,g);
    return physical_normalize({physical_exact_divide(n,h),
        column_mul(ad,physical_exact_divide(b.d,h))});
}
__device__ __forceinline__ PhysicalRatio physical_negate(PhysicalRatio a) {
    if(!column_is_zero(a.n))a.n.negative=!a.n.negative;return a;
}
__device__ __forceinline__ PhysicalRatio physical_multiply(PhysicalRatio a,PhysicalRatio b) {
    auto g=physical_gcd(a.n,b.d),h=physical_gcd(b.n,a.d);
    return physical_normalize({column_mul(physical_exact_divide(a.n,g),physical_exact_divide(b.n,h)),
        column_mul(physical_exact_divide(a.d,h),physical_exact_divide(b.d,g))});
}
__device__ __forceinline__ PhysicalRatio physical_divide(PhysicalRatio a,PhysicalRatio b) {
    return physical_multiply(a,physical_normalize({b.d,b.n}));
}
__device__ __forceinline__ int physical_compare(PhysicalRatio a,PhysicalRatio b,bool *overflow) {
    auto g=physical_gcd(a.d,b.d);
    auto x=column_mul(a.n,physical_exact_divide(b.d,g));
    auto y=column_mul(b.n,physical_exact_divide(a.d,g));
    *overflow=x.overflow||y.overflow;
    if(x.negative!=y.negative)return x.negative?-1:1;
    int c=column_compare(x,y);return x.negative?-c:c;
}

extern "C" __global__ void hnn_physical_operations(
    const PhysicalOperation *ops,uint32_t count,PhysicalRatio *values,uint32_t *failure) {
    uint32_t i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i>=count)return;
    // Stream-ordered device copy snapshots the PRECEDING level's obstruction
    // into word 1. It is immutable during this level. Every current cell still
    // contributes its refusal to word 0 by commutative OR; no same-level error
    // is hidden by a peer's scheduling order.
    auto op=ops[i];failure+=2*op.region;
    if(failure[1]!=0)return;
    auto a=values[op.a],b=values[op.b];PhysicalRatio r=a;
    bool overflow=false;uint32_t refused=0;
    switch(op.kind) {
    case 0:r=physical_add(a,b);break;
    case 1:r=physical_add(a,physical_negate(b));break;
    case 2:r=physical_multiply(a,b);break;
    case 3:r=physical_divide(a,b);break;
    case 4:r.n.negative=0;break;
    case 5:r=physical_compare(a,b,&overflow)>=0?a:b;break;
    case 6:r={column_nearest(a.n,a.d),column_u64(1)};break;
    case 7:{ // Signed upward rounding; radii independently require nonnegative input.
        auto q=column_ceil(a.n,a.d);
        if(a.n.negative){ColumnInteger rem{};q=column_divide(a.n,a.d,&rem);q.negative=!column_is_zero(q);}
        r={q,column_u64(1)};break;
    }
    case 8:if(physical_compare(a,b,&overflow)!=0)refused=32u;break;
    case 9:if(physical_compare(a,b,&overflow)>0)refused=32u;break;
    case 11:{
        uint32_t nb=0,db=0;
        for(int j=7;j>=0;--j){
            if(!nb&&a.n.limb[j])nb=j*32+32-__clz(a.n.limb[j]);
            if(!db&&a.d.limb[j])db=j*32+32-__clz(a.d.limb[j]);
        }
        r={column_u64(nb+db),column_u64(1)};break;
    }
    default:refused=32u;break;
    }
    if(overflow||r.n.overflow||r.d.overflow||column_is_zero(r.d))refused|=HNN_REFUSED_CARRIER;
    if(refused)atomicOr(failure,refused);
    values[op.out]=r;
}

// Only native-selected ending coordinates, fibres and folded receipts cross the
// bus. Reused unselected arithmetic scratch stays on the device until dropped.
extern "C" __global__ void hnn_physical_results(const PhysicalRatio *values,
    const PhysicalResult *indices,uint32_t count,const uint32_t *failure,PhysicalRatio *result) {
    uint32_t i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i<count&&failure[2*indices[i].region]==0)result[i]=values[indices[i].slot];
}

// Distinct mutable slots cannot alias an interned constant even when their
// present values happen to coincide. Every execution refreshes this ingress.
struct PhysicalIngress { uint32_t slot; PhysicalRatio value; };
extern "C" __global__ void hnn_physical_inputs(const PhysicalIngress *input,
    uint32_t count,PhysicalRatio *values) {
    uint32_t i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i<count)values[input[i].slot]=input[i].value;
}
