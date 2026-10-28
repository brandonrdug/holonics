"""Inspect the inherited GGUF and read its quantized coefficients as exact dyadic ratios.

Q4_K, Q5_K and Q6_K layouts follow GGML's public block format (ggml-quants.c).
This is a source/decoder bridge, not a claim that the whole model has been ported
into the Holonics recurrent tower. No foreign inference is needed to read a row.

Soulkiller is the existing equation-extraction route, recovered at 13f8c734:
crates/holonics-cuda/src/holonic_intelligence/operative_atlas.rs expands the source
operations; operative_identification.rs and operative_condensation.rs form and
return native restricted bodies through soulkiller/boundary.rs. This reader is
intake for that route. It does not replace it with a language-model service.
"""
import collections
from fractions import Fraction
import json
import math
from pathlib import Path
import struct

TYPES={0:('F32',1,4),1:('F16',1,2),8:('Q8_0',32,34),12:('Q4_K',256,144),13:('Q5_K',256,176),14:('Q6_K',256,210),30:('BF16',1,2)}
FIXED={0:'B',1:'b',2:'H',3:'h',4:'I',5:'i',6:'f',7:'?',10:'Q',11:'q',12:'d'}

class ModelSource:
    def __init__(self,path):
        self.path=Path(path).resolve();self.metadata={};self.tensors=[]
        with self.path.open('rb') as f:
            if f.read(4)!=b'GGUF':raise ValueError('not GGUF')
            self.version=self.unpack(f,'I');n=self.unpack(f,'Q');kv=self.unpack(f,'Q')
            for _ in range(kv):
                key=self.string(f);typ=self.unpack(f,'I')
                self.metadata[key]=self.value(f,typ,not key.startswith('tokenizer.'))
            for _ in range(n):
                name=self.string(f);dims=[self.unpack(f,'Q') for _ in range(self.unpack(f,'I'))]
                typ=self.unpack(f,'I');offset=self.unpack(f,'Q')
                self.tensors.append({'name':name,'shape':dims,'ggml_type':typ,'type':TYPES.get(typ,(f'type_{typ}',0,0))[0],'offset':offset})
            alignment=self.metadata.get('general.alignment',32)
            self.data_start=(f.tell()+alignment-1)//alignment*alignment
        self.by_name={t['name']:t for t in self.tensors}
    @staticmethod
    def unpack(f,fmt):
        size=struct.calcsize('<'+fmt);v=f.read(size)
        if len(v)!=size:raise ValueError('truncated GGUF')
        return struct.unpack('<'+fmt,v)[0]
    @classmethod
    def string(cls,f,keep=True):
        n=cls.unpack(f,'Q')
        if keep:return f.read(n).decode('utf-8',errors='replace')
        f.seek(n,1);return {'string_bytes':n}
    @classmethod
    def value(cls,f,typ,keep=True):
        if typ in FIXED:
            v=cls.unpack(f,FIXED[typ]);return v if keep else None
        if typ==8:return cls.string(f,keep)
        if typ==9:
            item=cls.unpack(f,'I');n=cls.unpack(f,'Q')
            if not keep and item in FIXED:f.seek(n*struct.calcsize('<'+FIXED[item]),1);return {'array_type':item,'count':n}
            if keep and n<4096:return [cls.value(f,item,True) for _ in range(n)]
            for _ in range(n):cls.value(f,item,False)
            return {'array_type':item,'count':n}
        raise ValueError('unknown metadata type '+str(typ))
    def summary(self):
        arch=self.metadata.get('general.architecture')
        blocks={}
        for t in self.tensors:
            parts=t['name'].split('.')
            if len(parts)>2 and parts[0]=='blk':blocks.setdefault(int(parts[1]),[]).append(t['name'])
        kinds={i:('recurrent/SSM' if any('.ssm_' in n for n in names) else 'attention') for i,names in blocks.items()}
        return {'source':str(self.path),'gguf_version':self.version,'architecture':arch,
                'tensor_count':len(self.tensors),'tensor_types':dict(collections.Counter(t['type'] for t in self.tensors)),
                'parameters':sum(math.prod(t['shape']) for t in self.tensors),
                'layers':kinds,'metadata':{k:v for k,v in self.metadata.items() if not k.startswith('tokenizer.')},
                'native_roles':{'embedding':'boundary chart','linear_projections':'stored element relations',
                    'recurrent_ssm':'continuing transported state','attention':'participation and transported value current',
                    'normalization':'receiver ratio chart','nonlinear_mlp':'constitutive relation','output_projection':'receiving face'},
                'execution':'coefficient-source inspection only; native execution must consume these decoded relations directly'}
    @staticmethod
    def half(b):return Fraction.from_float(struct.unpack('<e',b)[0])
    @classmethod
    def block(cls,raw,typ):
        if typ==0:return [Fraction.from_float(struct.unpack('<f',raw)[0])]
        if typ==1:return [cls.half(raw)]
        if typ==30:return [Fraction.from_float(struct.unpack('<f',b'\0\0'+raw)[0])]
        if typ==8:
            d=cls.half(raw[:2]);return [d*q for q in struct.unpack('<32b',raw[2:])]
        if typ in (12,13):
            d=cls.half(raw[:2]);minimum=cls.half(raw[2:4]);sc=raw[4:16]
            high=raw[16:48] if typ==13 else bytes(32)
            q=raw[48:] if typ==13 else raw[16:]
            def scale(j):
                if j<4:return sc[j]&63,sc[j+4]&63
                return (sc[j+4]&15)|((sc[j-4]>>6)<<4),(sc[j+4]>>4)|((sc[j]>>6)<<4)
            out=[]
            for group in range(4):
                a,b=scale(group*2);c,e=scale(group*2+1);qq=q[group*32:(group+1)*32]
                out.extend(d*a*((x&15)+(16 if high[j]&(1<<(2*group)) else 0))-minimum*b for j,x in enumerate(qq))
                out.extend(d*c*((x>>4)+(16 if high[j]&(2<<(2*group)) else 0))-minimum*e for j,x in enumerate(qq))
            return out
        if typ==14:
            ql=raw[:128];qh=raw[128:192];sc=struct.unpack('<16b',raw[192:208]);d=cls.half(raw[208:210]);out=[Fraction(0)]*256
            for block in range(2):
                for j in range(32):
                    lo=ql[block*64+j];lo2=ql[block*64+j+32];high=qh[block*32+j];k=j//16+block*8
                    qs=[((lo&15)|((high&3)<<4))-32,((lo2&15)|(((high>>2)&3)<<4))-32,
                        ((lo>>4)|(((high>>4)&3)<<4))-32,((lo2>>4)|(((high>>6)&3)<<4))-32]
                    for part,value in enumerate(qs):out[block*128+j+32*part]=d*sc[k+2*part]*value
            return out
        raise ValueError('coefficient decoder not implemented for '+str(typ))
    def row(self,name,row=0,count=32):
        t=self.by_name[name];width=t['shape'][0];rows=math.prod(t['shape'][1:])
        if not 0<=row<rows:raise ValueError('row outside tensor')
        _,block,size=TYPES[t['ggml_type']]
        if width%block:raise ValueError('row not aligned to its quantization block')
        count=min(count,width,256);start=self.data_start+t['offset']+row*(width//block)*size
        values=[]
        with self.path.open('rb') as f:
            f.seek(start)
            while len(values)<count:values.extend(self.block(f.read(size),t['ggml_type']))
        def ratio(v):
            return {'numerator':v.numerator,'denominator':v.denominator,
                    'dyadic':f'{v.numerator}@{-v.denominator.bit_length()+1}'}
        return {'tensor':t,'row':row,'row_width':width,'absolute_byte_offset':start,
                'coefficients':[ratio(v) for v in values[:count]],'source_scope':'exact values of the encoded quantized GGUF, not a reconstruction of pre-quantization weights'}

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('model',type=Path);p.add_argument('--out',type=Path);p.add_argument('--row');p.add_argument('--index',type=int,default=0);a=p.parse_args()
    model=ModelSource(a.model);result=model.row(a.row,a.index) if a.row else model.summary()
    if a.out:a.out.write_text(json.dumps(result,indent=2)+'\n')
    else:print(json.dumps(result,indent=2))
