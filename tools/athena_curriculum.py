"""Prepare the optional private, interleaved curriculum for build/athena.

python3 tools/athena_curriculum.py init ROOT STORE DATA K2 SIX WRITTEN
python3 tools/athena_curriculum.py audio ROOT FIRST STOP [--workers N]
python3 tools/athena_curriculum.py build ROOT FIRST STOP [--retention]
python3 tools/athena_curriculum.py check ROOT [--retention]

FIRST is inclusive and STOP exclusive. Parts are numbered from zero.
The first part and each subsequent group end at the four study checkpoints.
Use the same private ROOT across calls. The inputs are the indexed DOCS and
HELD store, the local dataset directory, the split files of the mixed hearing
and the six speaker folds, plus the held writing rasters. No downloads. Python dependencies for preparation
are pyahocorasick, numpy, pyarrow and soundfile. No source text goes into the
public tree. Output includes private conversational and research material.
"""

import argparse
import array
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import textwrap

from athena_screen import RASTER, WIDTH, Screen, rasters
from logic_panel import RELATION

MIB = 1<<20
STAGES = (87114958,256*MIB,1024*MIB,4096*MIB)
SPOKEN = 30  # a supplied boundary, distinct from the digit names
TEXT_BATCH = 8192
# Relative byte budgets for ordinary text, after the schools and senses.
SHARES = dict(dialogue=1,theory=19,logic=7,code=21,science=19,wikidata=2,harness=1,acts=4,math=13,books=13)
PRIVATE = frozenset(('dialogue','acts','harness'))
INDEXED = [k for k in SHARES if k!='math']
# Exclude sensitive looking lines and transport markup in private archives.
# This precaution does not make conversational training data safe to publish.
SENSITIVE = re.compile(rb'(?i)(?:authorization:|password\b|private[ _-]key|api[ _-]?key|access[ _-]?token|cookie:|'
                      rb'@\S{1,190}\.[A-Za-z]+|\b[0-9a-z_+/=-]{48,}\b|^\s*(?:<tool|<system|<environment))')
STAMP = re.compile(rb'(?m)^\[\d{4}-\d\d-\d\d [^\]\n]{0,40}\]\s*')
WORDS = re.compile(rb"[a-zA-Z][a-zA-Z'-]*")
WIKI_NOISE = re.compile(rb'(?i)(?:/[gm]/[0-9a-z_]+|\b(?:disambiguation|wikimedia|identifier|freebase|viaf|isni|lcauth|imdb|isbn|issn|oclc|sports[ -]reference)\b|\bid\s+[0-9a-z_./-]{3,})')
TINYGSM_DEF = re.compile(r'^[ \t]*def\s+simple_math_problem\s*\([^)]*\)\s*(?:->\s*[^:]+)?:\s*\n')
TINYGSM_DOC = re.compile(r'^[ \t]*(?:"""[\s\S]*?"""|\'\'\'[\s\S]*?\'\'\')[ \t]*\n?')
TINYGSM_RET = re.compile(r'\n[ \t]*return\s+result\s*$')
# Some shards echo the computed answer in the dataset's grading envelope
# (`print(f'<<<{...}>>>')`, including rounded/unit/non-terminal wrappers).
# Strip any grader-envelope print line inside wrapped TinyGSM functions while
# leaving ordinary Python `print(result)` / `print(value)` calls untouched.
TINYGSM_ECHO = re.compile(
    r"""(?m)^[ \t]*print[ \t]*\([ \t]*f?(['"])<<<[^\n]*>>>(?:\\n|\s)*\1[ \t]*\)[ \t]*(?:#[^\n]*)?$\n?"""
)
TINYGSM_TRAIL = re.compile(
    r"""(?:\n[ \t]*(?:#[^\n]*|print\((?:''|"")\)[ \t]*(?:#[^\n]*)?)?)*\Z"""
)
CONTROL = bytes.maketrans(bytes(c for c in range(32) if c not in (9,10)),b' '*30)
ROLES = {'wikidata':'wiki'}


def parts():
    sizes=[]
    for end in STAGES:
        left=end-sum(sizes)
        n=(left+128*MIB-1)//(128*MIB)
        sizes.extend((i+1)*left//n-i*left//n for i in range(n))
    return sizes


def stride(n):
    if n<=1:
        return 1
    return next(i for i in range(max(1,n*618//1000),n) if math.gcd(i,n)==1)


def groups(store,key,held=False):
    """Parse piece boundaries. The files contain no implicit separators."""
    stem=store/(('HELD_' if held else 'DOCS_')+key)
    offset=0
    active=None
    complete=False
    with stem.with_suffix('.tsv').open(encoding='utf-8') as f:
        if next(f).split()!=['document','title_octets','text_octets','opens','closes']:
            raise ValueError(f'wrong index for {key}')
        for line in f:
            doc,t,n,start,end=map(int,line.split())
            if min(t,n)<0 or start not in (0,1) or end not in (0,1):
                raise ValueError(f'broken piece in {key}')
            # A source may have filtered a leading or trailing piece.
            # Count its bytes but never join two document identifiers.
            if doc!=active or start:
                active, where, complete=doc,offset+t,bool(start)
            elif t:
                complete=False
            offset+=t+n
            if end:
                if complete:
                    yield where,offset-where
                active,complete=None,False
    if offset!=stem.with_suffix('.bin').stat().st_size:
        raise ValueError(f'incomplete index for {key}')


def clean(data,key):
    """Preserve ordinary whitespace, syntax and paragraph boundaries."""
    data=data.decode('utf-8',errors='replace').encode().replace(b'\r\n',b'\n').replace(b'\r',b'\n').translate(CONTROL)
    if key in PRIVATE:data=STAMP.sub(b'',data)
    kept=[]
    seen=Counter()
    for raw in data.split(b'\n'):
        line=raw.rstrip()
        if not line:
            if kept and kept[-1]:kept.append(b'')
            continue
        if len(line)>16384 and key!='books' or line.count(b'\xef\xbf\xbd')*40>len(line):continue
        if key in PRIVATE and SENSITIVE.search(line):continue
        if key=='wikidata' and (sum(c>=128 for c in line)*10>len(line) or WIKI_NOISE.search(line)):continue
        if line.count(b'<')>8 and line.count(b'>')>8 and key not in ('logic','code'):continue
        if len(line)>20:
            seen[line]+=1
            if seen[line]>2:continue
        kept.append(line)
    return b'\n'.join(kept).strip()


def tinygsm_turn(question, code):
    """Keep the question and computation, removing the TinyGSM answer envelope."""
    body, wrapped = TINYGSM_DEF.subn('', code.strip())
    body = TINYGSM_DOC.sub('', body, count=1)
    body = textwrap.dedent(body).strip()
    body, returned = TINYGSM_RET.subn('', body)
    if wrapped:
        body, stripped = TINYGSM_ECHO.subn('', body)
        if stripped:
            body = TINYGSM_TRAIL.sub('', body)
    body = body.strip()
    q = question.strip()
    return (q + '\n' + body if body else q).encode('utf-8', 'replace')


def python_codes_turn(record):
    """The Python Codes 25K source calls the assistant's opening 'input'.

    Read that field on the reply side. The combined 'text' field loses
    the boundary. Other instruction collections can use different roles.
    """
    parts = []
    for field in ('instruction', 'input', 'output'):
        value = record.get(field)
        if not isinstance(value, str):
            raise ValueError("expected text in Python Codes "+field)
        parts.append(clean(value.encode('utf8'), 'code'))
    question, opening, answer = parts
    if not question or not answer:
        raise ValueError("incomplete Python Codes turn")
    return question, b'\n'.join(part for part in (opening,answer) if part)


def exchange_requests(turns):
    """Return donor indices for the same ordered list of teaching turns.

    Each record contains a pool, request bytes and reply bytes. Preserve
    the pool, the request length in bytes and every reply position.
    Equal requests are contiguous after sorting. Rotating a group of n
    by its largest multiplicity m leaves exactly max(0, 2m-n) requests
    identical, the fewest possible. A whole group can be immovable.
    Both resulting streams still need a screen, including their joins.
    """
    groups = {}
    donor = []
    for i,(pool,q,y) in enumerate(turns):
        if not isinstance(q,bytes) or not isinstance(y,bytes) or not q or not y:
            raise ValueError("each side of a turn must be nonempty bytes")
        groups.setdefault((pool,len(q)),[]).append((q,i))
        donor.append(i)
    for group in groups.values():
        group.sort()
        m = max(Counter(q for q,_ in group).values())
        for i,(_,at) in enumerate(group):
            donor[at] = group[(i+m)%len(group)][1]
    return donor


def pieces(data):
    """Close a passage at a line end or a space. Never split a UTF-8 code point."""
    i=0
    while i<len(data):
        j=min(i+2048,len(data))
        if j<len(data):
            cut=data.rfind(b'\n',i+512,j)
            if cut<0:
                boundary=data.rfind(b'. ',i+512,j)
                if boundary>=0:cut=boundary
            if cut<0:cut=data.rfind(b' ',i+512,j)
            if cut>=0:j=cut+1
            else:
                while j>i and data[j]&192==128:j-=1
        if j<=i:raise ValueError('not a UTF-8 passage')
        block=data[i:j].strip(b'\n')
        if len(block)>=64:
            yield block+b'\n\n'
        i=j


def escape(x):
    return x.replace(b'\\',b'/').replace(b'\t',b' ').replace(b'\n',b'\\n')


def held_rows(texts,key,n):
    """Fixed off-stream continuation tasks. No model output selects a row."""
    choices=[]
    for text in texts:
        for b in pieces(text):
            b=b.strip()
            if len(b)<220 or len(WORDS.findall(b))<24:continue
            boundary=b.find(b' ',72,145)
            if boundary<0:continue
            p=b[:boundary+1]
            y=b[boundary+1:boundary+385].decode('utf-8','ignore').encode()
            if len(y)>=125 and len(set(p))>=14:choices.append((escape(p),escape(y)))
        if len(choices)>=1000:break
    choices=list(dict.fromkeys(choices))
    if not choices:raise ValueError('no viable held rows for '+key)
    for i in range(min(n,len(choices))):
        p,y=choices[i*len(choices)//min(n,len(choices))]
        yield f'{key}:{i}'.encode()+b'\t'+p+b'\t'+y+b'\n'


def from_held(store,key):
    with (store/f'HELD_{key}.bin').open('rb') as f:
        for where,n in groups(store,key,True):
            f.seek(where)
            yield clean(f.read(n),key)


def metadata(path):
    with path.open(encoding='utf-8') as f:
        for row in f:yield json.loads(row)


def dump(path,obj):
    path.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n',encoding='utf-8')


def settings(root):
    return {k:Path(v) for k,v in json.loads((root/'paths.json').read_text()).items()}


class Screens:
    """Several screens as one: rejected by any, every one's hits."""
    def __init__(self,screens):self.screens,self.width=screens,max(s.width for s in screens)
    def rejects(self,data):return any(s.rejects(data) for s in self.screens)
    def scan(self,paths,lesson_end=0):
        hits={}
        for s in self.screens:hits.update(s.scan(paths,lesson_end))
        return hits


def exclusions(root,tail=False):
    """The panel, the held tests and digits; and, where paths.json names them, the sealed sets (a panel of reserved prompts and
    held written digits read once, at the end), which no stream may hold either."""
    paths=settings(root)
    screen=Screen(root/'panel.tsv',paths['data']/'gsm8k-test/test.jsonl',
                  (paths['written'],paths['six']/'folds/4-held'),
                  paths['k2']/'rung-schools.txt' if tail else None)
    if 'sealed_panel' not in paths:return screen
    return Screens([screen,Screen(paths['sealed_panel'],None,(paths['sealed_written'],))])


def init(root,store,data,k2,six,written):
    root.mkdir(mode=0o700,parents=True,exist_ok=False)
    for sub in ('index','audio','recurrent','retention'): (root/sub).mkdir()
    paths={'store':store,'data':data,'k2':k2,'six':six,'written':written}
    for f in (written,six/'folds/4-held'):
        if len(set(rasters(f)))!=500:raise ValueError('incomplete or duplicate held rasters')
    dump(root/'paths.json',{k:str(v.resolve()) for k,v in paths.items()})
    for k in INDEXED:
        offsets=array.array('Q',itertools.chain.from_iterable(groups(store,k)))
        with (root/'index'/k).open('xb') as f:offsets.tofile(f)
        print(k,len(offsets)//2,'documents',flush=True)

    libri=data/'librispeech'
    train=list(metadata(libri/'train-clean-100.manifest.jsonl'))
    dev=list(metadata(libri/'dev-clean.manifest.jsonl'))
    for field in ('id','speaker_id'):
        if {r[field] for r in train} & {r[field] for r in dev}:raise ValueError('audio overlap')
    with (root/'panel.tsv').open('xb') as out:
        out.write((six/'complete.tsv').read_bytes().rstrip(b'\n')+b'\n')
        for key in INDEXED:
            out.writelines(held_rows(from_held(store,key),ROLES.get(key,key),8))
        out.writelines(held_rows((r['transcript'].encode() for r in dev),'transcript',8))
        out.writelines(held_rows((r['question'].encode() for r in metadata(data/'gsm8k-test/test.jsonl')),'math',8))
    # Rows for the six held speakers are never teaching material here.
    # The general learner uses fold four, the same assignment as the
    # original mixed hearing. Separate trials use all six assignment files.
    if (k2/'rung-spoken.txt').read_bytes()!=(six/'folds/4-train').read_bytes():
        raise ValueError('incorrect speech assignment')
    slices=len(parts())
    step=stride(len(train))
    for i in range(slices):
        with (root/'index'/f'libri-{i:02d}.jsonl').open('x',encoding='utf-8') as f:
            for j in range(i,len(train),slices):
                r=train[(j*step)%len(train)]
                if r['split']!='train-clean-100' or r['role']!='training':raise ValueError('non-training recording')
                print(json.dumps(r),file=f)
    print('parts',slices,'train recordings',len(train),'held recordings',len(dev),flush=True)


def acoustic_turn(p):
    """The five partitions from the digit chart at a local energy scale."""
    import numpy as np
    import gesture_panel as ear
    power=p.sum(axis=1)
    peak=int(power.max())
    if not peak:return None
    span=np.flatnonzero(power>=(peak+99)//100)
    levels=[math.isqrt(math.isqrt((peak**4<<k)>>48)) for k in range(48)]
    bright=np.searchsorted(levels,p[span[0]:span[-1]+1])
    stacked=np.concatenate([ear.stretch(bright,m) for m in (1,2,4,8,13)])
    pixels=(stacked*8//49).astype('uint8').tobytes()
    if len(pixels)!=WIDTH*WIDTH:raise ValueError('unexpected chart')
    return pixels


def raster(record):
    """Preserve a sentence as a succession of turns, each about one second.
    The short utterances that taught digit names retain their original
    charts. There is just one transcript boundary for a whole sentence.
    """
    import numpy as np
    import soundfile as sf
    import gesture_panel as ear
    path=Path(record['source_root'])/record['flac_path']
    raw,hz=sf.read(path,dtype='int16')
    if raw.ndim!=1 or hz!=16000 or len(raw)!=record['sample_count']:
        raise ValueError('unexpected recording')
    x=raw[:len(raw)//2*2].astype('int64').reshape(-1,2).sum(axis=1)//2
    step=ear.WINDOW//4
    v=np.lib.stride_tricks.sliding_window_view(np.pad(x,ear.WINDOW//2),ear.WINDOW)[::step]
    p=ear.spectrum(v)
    count=max(1,(len(p)*step+hz//4)//(hz//2))
    pixels=b''.join(turn for frames in np.array_split(p,count) if (turn:=acoustic_turn(frames)))
    if not pixels:return None
    tag=bytes([SPOKEN])
    return tag+pixels+tag+b'\n'+clean(record['transcript'].encode(),'transcript')+b'\n'


def audio(root,first,stop,workers):
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i in range(first,stop):
            target=root/'audio'/f'{i:02d}.bin'
            if target.exists():continue
            records=metadata(root/'index'/f'libri-{i:02d}.jsonl')
            stage=target.with_suffix('.part')
            count=0
            with stage.open('wb') as out:
                for data in pool.map(raster,records,chunksize=6):
                    if data is None:continue
                    out.write(len(data).to_bytes(4,'little')+data)
                    count+=1
            stage.rename(target)
            print('audio',i,count,'utterances',target.stat().st_size,'bytes',flush=True)


def docs(root,paths,key,i):
    """Disjoint subsets of complete documents for each part. A stride over
    the whole index avoids taking just the head of any one archive."""
    slices=len(parts())
    if key=='math':
        import pyarrow.parquet as pq
        files=sorted((paths['data']/'tinygsm').rglob('train-*.parquet'))
        laps=(slices+len(files)-1)//len(files)
        source=pq.ParquetFile(files[i%len(files)])
        for k in range(i//len(files),source.num_row_groups,laps):
            group=source.read_row_group(k,columns=['question','code'],use_threads=False)
            for row in group.to_pylist():
                yield tinygsm_turn(row['question'], row['code'])
        return
    offsets=array.array('Q',(root/'index'/key).read_bytes())
    n=len(offsets)//2
    step=stride(n)
    with (paths['store']/f'DOCS_{key}.bin').open('rb') as f:
        for j in range(i,n,slices):
            a=2*((j*step)%n)
            where,size=offsets[a:a+2]
            f.seek(where)
            whole=f.read(size)
            if len(whole)!=size:raise ValueError(f'short document in {key}')
            if key=='harness':
                yield from messages(whole)
            else:
                yield whole


def messages(whole):
    """Recover user and assistant text from compacted private history.
    Skip the carrier and metadata of the compacted records."""
    plain=[]
    for line in whole.splitlines():
        if b'"replacement_history"' not in line:
            plain.append(line)
            continue
        if plain:
            yield b'\n'.join(plain)
            plain.clear()
        try:
            history=json.loads(line)
        except (ValueError,UnicodeError):
            continue
        if not isinstance(history,dict):continue
        rows=history.get('replacement_history')
        if not isinstance(rows,list):continue
        for row in rows:
            if not isinstance(row,dict) or row.get('role') not in ('user','assistant'):continue
            if row.get('type')!='message' or not isinstance(row.get('content'),list):continue
            for item in row['content']:
                if not isinstance(item,dict) or item.get('type') not in ('input_text','output_text'):continue
                text=item.get('text')
                if isinstance(text,str) and not text.lstrip().startswith(('<','[tool')):
                    yield text.encode('utf-8','replace')
    if plain:yield b'\n'.join(plain)


def texts(root,paths,key,i,screen,counts):
    accepted=set()
    tail=b'\n\n'
    used=0
    for raw in docs(root,paths,key,i):
        counts['documents']+=1
        for block in pieces(clean(raw,key)):
            if block in accepted:
                counts['duplicate']+=1
            elif screen.rejects(tail+block):
                counts['excluded']+=1
            else:
                accepted.add(block)
                used+=len(block)
                tail=(tail+block)[1-screen.width:]
                if used>=TEXT_BATCH:
                    used=0
                    tail=b'\n\n'
                yield block


def packed(lines,target):
    buf=bytearray()
    for line in lines:
        buf.extend(line)
        if len(buf)>=target:
            yield bytes(buf)
            buf.clear()
    if buf:yield bytes(buf)


def records(path):
    with path.open('rb') as f:
        while raw:=f.read(4):
            n=int.from_bytes(raw,'little')
            v=f.read(n)
            if len(raw)!=4 or n<RASTER or len(v)!=n:raise ValueError('incomplete recording')
            yield v


def relation_rows(text,i):
    """Use consecutive quarters of the relation stream. The source
    interleaves its sentence forms, so a stride of four would select
    just one form. Over a cycle each row occurs exactly once."""
    lines=list(RELATION.finditer(text))
    slot=(i-1)%4
    if i:lines=lines[slot*len(lines)//4:(slot+1)*len(lines)//4]
    for match in lines:yield match.group()+b'\n'


DIVISION = re.compile(rb'(?m)^\d+ / \d+ = \d+$')


def stage_of(i):
    """The study stage a part belongs to, and its place among the stage's parts."""
    ends=[sum(parts()[:j+1]) for j in range(len(parts()))]
    s=next(k for k,end in enumerate(STAGES) if ends[i]<=end)
    first=0 if not s else next(j for j in range(len(parts())) if ends[j]>STAGES[s-1])
    last=next(j for j in range(len(parts())) if ends[j]==STAGES[s])
    return s,i-first,last-first+1


def lessons(root,paths,i,retention,screen,counts):
    """Rehearsal is explicit. In the retention branch, leave out every
    digit school and handwriting turn after the identical first part.
    The named digits, written and spoken, are split in four: a quarter
    in the first lesson and a new quarter spread over each later stage,
    so that more heard is digits never heard. The division lines of the
    December rung's prose stand with the schools."""
    k2=paths['k2']
    def admitted(key,rows):
        for line in rows:
            if screen.rejects(line):counts[key]['excluded']+=1
            else:
                counts[key]['examples']+=1
                yield line
    def turns(key):
        b=(k2/f'rung-{key}.txt').read_bytes()
        n,extra=divmod(len(b),RASTER)
        if extra or any(b[j]!=10 for j in range(RASTER-1,len(b),RASTER)):
            raise ValueError('incomplete digit raster')
        s,j,m=stage_of(i)
        lo,hi=s*n//len(STAGES),(s+1)*n//len(STAGES) # the stage's quarter
        for k in range(lo+j*(hi-lo)//m,lo+(j+1)*(hi-lo)//m): # this part's share of it
            yield b[k*RASTER:(k+1)*RASTER]
    blocks={}
    if i==0 or not retention:
        school=(k2/'rung-schools.txt').read_bytes().splitlines(keepends=True)
        division=[m.group()+b'\n' for m in DIVISION.finditer((k2/'rung-prose.txt').read_bytes())]
        blocks['schools']=list(packed(admitted('schools',school+division),2048))
        blocks['written']=list(packed(admitted('written',turns('written')),32*RASTER))
        blocks['spoken']=list(packed(admitted('spoken',turns('spoken')),16*RASTER))
    selected=relation_rows((k2/'rung-prose.txt').read_bytes(),i)
    blocks['relations']=list(packed(admitted('relations',selected),4096))
    libri=records(root/'audio'/f'{i:02d}.bin')
    blocks['libri']=list(packed(admitted('libri',libri),8192))
    return blocks


def folder(root,retention):
    return root/('retention' if retention else 'recurrent')


def digest(path):
    # The evaluator and the next loaded state share a memory limit.
    # Release the file pages as they are checked, including a cold
    # multi-GiB state and the final cumulative teaching prefix.
    h = hashlib.sha256()
    with path.open('rb') as f:
        while block := f.read(4*MIB):
            h.update(block)
            if hasattr(os,"posix_fadvise") and len(block)==4*MIB:
                try:
                    os.posix_fadvise(f.fileno(),f.tell()-len(block),len(block),os.POSIX_FADV_DONTNEED)
                except (AttributeError,OSError):
                    pass
    return h.hexdigest()


def build(root,i,retention,screen):
    dest=folder(root,retention)
    file=dest/f'{i:02d}.bin'
    if file.exists():raise FileExistsError(file)
    paths=settings(root)
    counts={key:Counter() for key in [*SHARES,'schools','written','spoken','relations','libri']}
    blocks=lessons(root,paths,i,retention,screen,counts)
    room=parts()[i]-sum(len(x) for groups in blocks.values() for x in groups)
    needed=room
    # Archive size can bind the smaller private sources. The last source
    # fills their unused quota. No restart from the head of the archive.
    for key,share in SHARES.items():
        budget=room*share//sum(SHARES.values()) if key!='books' else needed
        data=[]
        for line in texts(root,paths,key,i,screen,counts[key]):
            if len(line)>budget:
                if key=='books' and budget:
                    prefix=line[:max(0,budget-2)].decode('utf-8','ignore').encode()
                    data.append(prefix+b'\n'*(budget-len(prefix)))
                    needed-=budget
                break
            data.append(line)
            budget-=len(line)
            needed-=len(line)
        if not data:raise ValueError(f'no material for {key} in part {i}')
        counts[key]['passages']=len(data)
        blocks[key]=list(packed(data,TEXT_BATCH))
    if needed:raise ValueError(f'short of text by {needed} bytes')
    # Spread *each* source over the full part, in local document order.
    # Schedules use cumulative bytes. Ties keep the listed source order.
    order=[]
    for key,group in blocks.items():
        size=sum(map(len,group))
        if not size:raise ValueError('empty source '+key)
        counts[key]['bytes']=size
        offset=0
        for x in group:
            order.append(((2*offset+len(x))*parts()[i]//(2*size),key,x))
            offset+=len(x)
    order.sort(key=lambda row:row[0])
    tmp=file.with_suffix('.part')
    with tmp.open('wb') as f,file.with_suffix('.tsv').open('w',encoding='utf-8') as log:
        print('offset\tlength\tsource',file=log)
        for _,key,data in order:
            print(f.tell(),len(data),key,sep='\t',file=log)
            f.write(data)
        if f.tell()!=parts()[i]:raise ValueError('unexpected output length')
    hits=screen.scan([tmp])
    if hits:raise ValueError(f'exclusion in emitted bytes {hits}')
    report=dict(part=i,bytes=tmp.stat().st_size,sha256=digest(tmp),panel=digest(root/'panel.tsv'),sources=counts)
    dump(file.with_suffix('.json'),report)
    tmp.rename(file)
    print('part',i,report['bytes'],report['sha256'],'screen clear',flush=True)


def screen_stream(root,files,retention):
    """Recheck all the joins. The retention test adds a stricter screen
    after the common first part. Every later chart is also compared to
    the teaching set of writing after projection to the actual levels."""
    hits=exclusions(root,tail=retention).scan(files,lesson_end=parts()[0] if retention else 0)
    if hits:raise ValueError(f'exclusion across the emitted stream {hits}')
    if not retention or len(files)<2:return
    ink=set(rasters(settings(root)['k2']/'rung-written.txt'))
    size=WIDTH*WIDTH
    band=re.compile(rb'[\x00-\x07]+')
    for path in files[1:]:
        data=path.read_bytes()
        for m in band.finditer(data):
            if (m.end()-m.start())%size:raise ValueError('a cut turn')
            for offset in range(m.start(),m.end(),size):
                if data[offset:offset+size] in ink:raise ValueError('a repeated handwriting example')


def check(root,retention):
    files=sorted(folder(root,retention).glob('*.bin'))
    if not files:raise ValueError('no parts')
    total=Counter()
    for i,file in enumerate(files):
        report=json.loads(file.with_suffix('.json').read_text())
        if (report['part']!=i or report['panel']!=digest(root/'panel.tsv') or
            report['bytes']!=file.stat().st_size or report['bytes']!=parts()[i] or report['sha256']!=digest(file)):
            raise ValueError(f'inconsistent manifest for {file}')
        pos=0
        ledger=Counter()
        with file.with_suffix('.tsv').open() as f:
            next(f)
            for row in f:
                start,n,source=row.split()
                if int(start)!=pos or int(n)<=0:raise ValueError('broken source interval')
                pos+=int(n)
                ledger[source]+=int(n)
        if pos!=parts()[i] or ledger!=Counter({k:v.get('bytes',0) for k,v in report['sources'].items()}):
            raise ValueError('incorrect source totals')
        total.update(ledger)
    screen_stream(root,files,retention)
    if not retention:
        for key in ('written','spoken'): # more heard is digits never heard: each named digit at most once (an image the
            b=(settings(root)['k2']/f'rung-{key}.txt').read_bytes() # source holds twice, as often as it holds it)
            kept=Counter(b[k:k+RASTER] for k in range(0,len(b),RASTER))
            heard=Counter()
            for path in files:
                for row in path.with_suffix('.tsv').read_text().splitlines()[1:]:
                    start,n,source=row.split()
                    if source!=key:continue
                    with path.open('rb') as f:
                        f.seek(int(start)); block=f.read(int(n))
                    heard.update(block[k:k+RASTER] for k in range(0,len(block),RASTER))
            if any(v>kept[x] for x,v in heard.items()):raise ValueError(f'a {key} digit heard more often than its source holds it')
            print(key,'digits heard once each:',len(heard))
    print(len(files),'parts',sum(total.values()),'bytes, screen clear')
    for k in sorted(total):print(k,total[k],sep='\t')


def main():
    parser=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    commands=parser.add_subparsers(dest='command',required=True)
    for action in ('init','audio','build','check'):
        p=commands.add_parser(action)
        p.add_argument('root',type=Path)
        if action=='init':
            for key in ('store','data','k2','six','written'):p.add_argument(key,type=Path)
        if action in ('audio','build'):
            p.add_argument('first',type=int)
            p.add_argument('stop',type=int)
        if action=='audio':p.add_argument('--workers',type=int,default=4)
        if action in ('build','check'):p.add_argument('--retention',action='store_true')
    args=parser.parse_args()
    if hasattr(args,'first') and not 0<=args.first<args.stop<=len(parts()):parser.error('part range')
    if args.command=='init':init(args.root,args.store,args.data,args.k2,args.six,args.written)
    elif args.command=='audio':audio(args.root,args.first,args.stop,args.workers)
    else:
        if args.command=='build':
            screen=exclusions(args.root)
            tail=exclusions(args.root,tail=True) if args.retention and args.stop>1 else screen
            for i in range(args.first,args.stop):
                build(args.root,i,args.retention,tail if i else screen)
        else:check(args.root,args.retention)


if __name__=='__main__':main()
