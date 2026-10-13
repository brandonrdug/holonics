// The finite conditional column law in its own positive mesh (Refs #76 #73).
// A center and radius are integer mesh coordinates. Each normalized operator row has
// its own exact denominator. No intermediate split is inserted in T; radii use |T|.
// The wider checked operations are recovered from 13f8c734:exact_integer.cuh,
// only for the products/divisions consumed here. Narrow dot products retain the
// existing 128-bit l1 certificate; a wider row/product uses the checked limb path.
#pragma once
#include <stdint.h>

struct ColumnInteger {
    uint32_t limb[8];
    uint32_t negative;
    uint32_t overflow;
};

__device__ __forceinline__ ColumnInteger column_zero() { return {}; }
__device__ __forceinline__ bool column_is_zero(const ColumnInteger &a) {
    uint32_t any = 0;
    for (int i=0;i<8;++i) any |= a.limb[i];
    return any == 0;
}
__device__ __forceinline__ ColumnInteger column_u64(uint64_t a) {
    ColumnInteger r{}; r.limb[0]=(uint32_t)a; r.limb[1]=(uint32_t)(a>>32); return r;
}
__device__ __forceinline__ ColumnInteger column_i64(int64_t a) {
    ColumnInteger r=column_u64(a<0 ? uint64_t(-(a+1))+1 : uint64_t(a));
    r.negative=a<0; return r;
}
__device__ __forceinline__ ColumnInteger column_wide(wide a) {
    uwide m=hnn_magnitude(a); ColumnInteger r{};
    for(int i=0;i<4;++i) r.limb[i]=(uint32_t)(m>>(i*32));
    r.negative=a<0; return r;
}
__device__ __forceinline__ wide column_carrier(const ColumnInteger &a) {
    uwide m=0;for(int i=0;i<4;++i)m|=uwide(a.limb[i])<<(i*32);
    return a.negative ? -(wide)m : (wide)m;
}
__device__ __forceinline__ int column_compare(const ColumnInteger &a,const ColumnInteger &b) {
    for(int i=7;i>=0;--i) { if(a.limb[i]<b.limb[i])return -1; if(a.limb[i]>b.limb[i])return 1; }
    return 0;
}
__device__ __forceinline__ ColumnInteger column_add_magnitude(const ColumnInteger &a,const ColumnInteger &b) {
    ColumnInteger r{}; uint64_t c=0;
    for(int i=0;i<8;++i) { uint64_t v=uint64_t(a.limb[i])+b.limb[i]+c; r.limb[i]=(uint32_t)v; c=v>>32; }
    r.overflow=a.overflow|b.overflow|(c!=0); return r;
}
__device__ __forceinline__ ColumnInteger column_sub_magnitude(const ColumnInteger &a,const ColumnInteger &b) {
    ColumnInteger r{}; uint64_t borrow=0;
    for(int i=0;i<8;++i) { uint64_t x=a.limb[i],y=uint64_t(b.limb[i])+borrow; r.limb[i]=(uint32_t)(x-y); borrow=x<y; }
    r.overflow=a.overflow|b.overflow|(borrow!=0); return r;
}
__device__ __forceinline__ ColumnInteger column_add(const ColumnInteger &a,const ColumnInteger &b) {
    if(a.negative==b.negative) { auto r=column_add_magnitude(a,b); r.negative=a.negative&&!column_is_zero(r); return r; }
    int order=column_compare(a,b);
    auto r=order>=0 ? column_sub_magnitude(a,b) : column_sub_magnitude(b,a);
    r.negative=(order>=0?a.negative:b.negative)&&!column_is_zero(r); return r;
}
__device__ __forceinline__ ColumnInteger column_sub(const ColumnInteger &a,ColumnInteger b) {
    if(!column_is_zero(b))b.negative=!b.negative; return column_add(a,b);
}
__device__ __forceinline__ ColumnInteger column_mul(const ColumnInteger &a,const ColumnInteger &b) {
    ColumnInteger r{};
    for(int i=0;i<8;++i) {
        uint64_t carry=0;
        for(int j=0;j+i<8;++j) {
            uint64_t p=uint64_t(a.limb[i])*b.limb[j]+r.limb[i+j]+carry;
            r.limb[i+j]=(uint32_t)p; carry=p>>32;
        }
        if(carry)r.overflow=1;
        for(int j=8-i;j<8;++j)if(a.limb[i]&&b.limb[j])r.overflow=1;
    }
    r.negative=(a.negative!=b.negative)&&!column_is_zero(r);
    r.overflow|=a.overflow|b.overflow; return r;
}
// Positive magnitude long division, with the exact remainder. Signed division is
// handled by the nearest rule below; zero/overflowed divisors refuse explicitly.
__device__ __forceinline__ ColumnInteger column_divide(const ColumnInteger &a,const ColumnInteger &d,ColumnInteger *rem) {
    ColumnInteger q{}; *rem=a; rem->negative=0;
    if(a.overflow||d.overflow||d.negative||column_is_zero(d)) {q.overflow=1;return q;}
    int ab=0,db=0;
    for(int i=7;i>=0;--i) {
        if(!ab&&a.limb[i])ab=i*32+32-__clz(a.limb[i]);
        if(!db&&d.limb[i])db=i*32+32-__clz(d.limb[i]);
    }
    if(ab<db)return q;
    int shift=ab-db,words=shift/32,bits=shift%32;
    ColumnInteger divisor{};
    for(int i=0;i<8-words;++i) {
        uint64_t v=uint64_t(d.limb[i])<<bits;
        divisor.limb[i+words]|=(uint32_t)v;
        if(i+words+1<8)divisor.limb[i+words+1]|=(uint32_t)(v>>32);
        else if(v>>32){q.overflow=1;return q;}
    }
    for(int bit=shift;bit>=0;--bit) {
        if(column_compare(*rem,divisor)>=0) {
            *rem=column_sub_magnitude(*rem,divisor); q.limb[bit/32]|=uint32_t(1)<<(bit%32);
        }
        uint32_t carry=0;
        for(int i=7;i>=0;--i) {uint32_t next=divisor.limb[i]&1;divisor.limb[i]=(divisor.limb[i]>>1)|(carry<<31);carry=next;}
    }
    q.overflow|=rem->overflow; return q;
}
__device__ __forceinline__ ColumnInteger column_nearest(const ColumnInteger &a,const ColumnInteger &d) {
    ColumnInteger rem{},q=column_divide(a,d,&rem);
    // Compare r against d-r, avoiding an overflowing 2r. Negative half ties
    // round toward zero, positive half ties upward: exact floor(a/d+1/2).
    auto other=column_sub_magnitude(d,rem); int cmp=column_compare(rem,other);
    if(a.negative ? cmp>0 : cmp>=0)q=column_add_magnitude(q,column_u64(1));
    q.negative=a.negative&&!column_is_zero(q); return q;
}
__device__ __forceinline__ ColumnInteger column_ceil(const ColumnInteger &a,const ColumnInteger &d) {
    ColumnInteger rem{},q=column_divide(a,d,&rem);
    if(!column_is_zero(rem))q=column_add_magnitude(q,column_u64(1)); return q;
}
__device__ __forceinline__ bool column_counter(const ColumnInteger &a,int64_t *out) {
    for(int i=2;i<8;++i)if(a.limb[i])return false;
    uint64_t m=(uint64_t(a.limb[1])<<32)|a.limb[0];
    if(a.overflow||m>(a.negative?(uint64_t(1)<<63):uint64_t(INT64_MAX)))return false;
    *out=a.negative ? int64_t(uint64_t(0)-m) : int64_t(m); return true;
}

struct ColumnRows {
    const uint32_t *offset,*index;
    const ColumnInteger *coefficient;
    const int64_t *narrow;
    const uint32_t *narrow_row;
    const ColumnInteger *denominator;
};

__device__ __forceinline__ ColumnInteger column_dot(
    ColumnRows map,uint32_t row,const int64_t *values,bool absolute) {
    ColumnInteger sum{}; bool fast=map.narrow_row[row]!=0;
    if(fast) {
        uwide ring=0,cert=0;
        for(uint32_t j=map.offset[row];j<map.offset[row+1];++j) {
            uwide pm=0;wide p;
            if(map.narrow_row[row]==1) {
                p=hnn_word_product(map.narrow[j],values[map.index[j]]);
                pm=hnn_magnitude(p);
            } else {
                p=hnn_bounded_product(values[map.index[j]],column_carrier(map.coefficient[j]),&pm);
            }
            ring+=absolute?pm:(uwide)p;cert=hnn_certify(cert,pm);
        }
        fast=cert<HNN_CARRIER_BOUND;
        if(fast)sum=column_wide((wide)ring);
    }
    if(!fast) {
        ColumnInteger l1{};
        for(uint32_t j=map.offset[row];j<map.offset[row+1];++j) {
            auto term=column_mul(map.coefficient[j],column_i64(values[map.index[j]]));
            if(absolute)term.negative=0;
            sum=column_add(sum,term);term.negative=0;l1=column_add_magnitude(l1,term);
        }
        sum.overflow|=l1.overflow;
    }
    return sum;
}

extern "C" __global__ void hnn_conditional_columns(
    ColumnRows center_rows,ColumnRows radius_rows,const ColumnInteger *common_denominator,
    const ColumnInteger *center_weight,const ColumnInteger *radius_weight,
    const ColumnInteger *mesh_ratio_n,const ColumnInteger *mesh_ratio_d,
    const int64_t *center,const int64_t *radius,const ColumnInteger *forcing_n,
    const ColumnInteger *forcing_d,const ColumnInteger *bound_n,const ColumnInteger *bound_d,
    uint32_t rows,uint32_t vectors,int64_t *next_center,int64_t *next_radius,uint32_t *status) {
    uint32_t slot=blockIdx.x*blockDim.x+threadIdx.x;
    if(slot>=rows*vectors)return;
    uint32_t row=slot%rows,base=(slot/rows)*rows;
    auto sum=column_dot(center_rows,row,center+base,false);
    auto absolute=column_dot(radius_rows,row,radius+base,true);
    auto d=column_mul(center_rows.denominator[row],forcing_d[slot]);
    auto y=column_add(column_mul(sum,forcing_d[slot]),column_mul(forcing_n[slot],center_rows.denominator[row]));
    auto c=column_nearest(y,d);
    auto defect=column_sub(y,column_mul(c,d));defect.negative=0;
    // |T| acts in the radius mesh, while the center-rounding defect is
    // transported by q_center/q_radius. Join exact row denominators once;
    // identical meshes retain the original denominator and arithmetic.
    auto rd=column_mul(column_mul(common_denominator[row],forcing_d[slot]),mesh_ratio_d[row]);
    auto transported=column_mul(column_mul(column_mul(absolute,radius_weight[row]),forcing_d[slot]),mesh_ratio_d[row]);
    auto rounding=column_mul(column_mul(defect,center_weight[row]),mesh_ratio_n[row]);
    auto r=column_ceil(column_add_magnitude(transported,rounding),rd);
    auto left=column_mul(r,bound_d[slot]);
    uint32_t failure=(sum.overflow||absolute.overflow||d.overflow||y.overflow||c.overflow||
        defect.overflow||rd.overflow||transported.overflow||rounding.overflow||r.overflow||left.overflow)?HNN_REFUSED_CARRIER:0;
    if(!failure&&column_compare(left,bound_n[slot])>0)failure=16u;
    int64_t ci=0,ri=0;
    if(!failure&&(!column_counter(c,&ci)||!column_counter(r,&ri)))failure=HNN_REFUSED_WORD;
    next_center[slot]=ci;next_radius[slot]=ri;status[slot]=failure;
}

extern "C" __global__ void hnn_conditional_status(const uint32_t *status,uint32_t count,uint32_t *joined) {
    uint32_t bits=0;
    for(uint32_t i=threadIdx.x;i<count;i+=blockDim.x)bits|=status[i];
    if(bits)atomicOr(joined,bits);
}
// Whole-panel commit: every cell observes the same preceding stream-ordered
// status reduction. A refused cell leaves EVERY prior center/radius unchanged.
extern "C" __global__ void hnn_conditional_commit(
    const int64_t *next_center,const int64_t *next_radius,const uint32_t *joined,
    uint32_t count,int64_t *center,int64_t *radius) {
    uint32_t i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i<count&&joined[0]==0){center[i]=next_center[i];radius[i]=next_radius[i];}
}
