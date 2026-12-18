"""An exterior exclusion screen for the byte streams supplied to Athena.

python3 tools/athena_screen.py PANEL.tsv PASSAGE [...] [--gsm TEST.jsonl]

Use the exact encoded teaching bytes. Keep seen arithmetic as a positive
control. Everything else protects the complete prompt and response. Long
continuations additionally protect their actual prompt and each aligned
32-byte block of the reference. Any 64 consecutive bytes of the reference
contain at least one such block. This conservative screen can reject shorter
matches as well. Matching spans input block boundaries. The only external
dependency for the screen is pyahocorasick.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path


LONG = frozenset(('world','fresh','dialogue','theory','code','science','logic','math','transcript','harness','acts','wiki','books'))
SEEN = frozenset(('seen+','seen-'))
WIDTH = 28
RASTER = WIDTH*WIDTH+3


def rasters(path):
    """Compare the perceived interior, independent of its supplied name."""
    with Path(path).open('rb') as f:
        while row:=f.read(RASTER):
            if len(row)!=RASTER or row[0]!=row[-2] or row[-1]!=10 or max(row[1:-2])>=8:
                raise ValueError(f'invalid raster in {path}')
            yield row[1:-2]


def unescape(x):
    return x.replace(b'\\n', b'\n').replace(b'\\t', b'\t')


def panel_rows(path):
    labels = set()
    with Path(path).open('rb') as f:
        for raw in f:
            row = raw.rstrip(b'\n').split(b'\t')
            if len(row)!=3 or not all(row):
                raise ValueError('expected three nonempty panel fields')
            key = row[0].decode('ascii')
            if key in labels:
                raise ValueError('a repeated question label')
            labels.add(key)
            yield key, unescape(row[1]), unescape(row[2])


def pieces(x):
    for i in range(0,len(x)-31,32):
        yield x[i:i+32]


class Screen:
    def __init__(self, panel, gsm=None, shown=(), school=None):
        import ahocorasick

        self.words = ahocorasick.Automaton()
        items = defaultdict(list)
        self.width = 0
        for key,p,y in panel_rows(panel):
            kind = key.split(':')[0]
            if kind in SEEN and school is None:
                continue
            if y.strip(b'.'):
                items[p+y].append(('answer',key))
            if kind in LONG or kind=='prose' or len(p)>=24:
                items[p].append(('prompt',key))
            if kind in LONG:
                for gram in pieces(y):
                    items[gram].append(('block',key))
        if gsm:
            with Path(gsm).open(encoding='utf-8') as f:
                for n,line in enumerate(f):
                    q=json.loads(line)['question'].encode()
                    for gram in pieces(q) if len(q)>=32 else [q]:
                        if gram:
                            items[gram].append(('test','gsm:'+str(n)))
        for path in shown:
            for i,interior in enumerate(rasters(path)):
                items[interior].append(('raster',Path(path).name+':'+str(i)))
        if school is not None:
            for i,line in enumerate(dict.fromkeys(Path(school).read_bytes().splitlines())):
                if line.strip():
                    items[line].append(('lesson','school:'+str(i)))
        for pattern,labels in items.items():
            if not pattern:
                raise ValueError('empty exclusion')
            self.words.add_word(pattern.decode('latin1'),(len(pattern),tuple(labels)))
            self.width=max(self.width,len(pattern))
        self.words.make_automaton()

    def rejects(self,data):
        return next(self.words.iter(data.decode('latin1')),None) is not None

    def find(self,chunks):
        tail = b''
        at=0
        for block in chunks:
            text=(tail+block).decode('latin1')
            for i,(size,keys) in self.words.iter(text):
                if i>=len(tail):
                    begin=at+i+1-len(tail)-size
                    for reason,key in keys:
                        yield reason,key,begin,size
            at+=len(block)
            tail=text[-(self.width-1):].encode('latin1') if self.width>1 else b''

    def scan(self,paths,lesson_end=0):
        def stream():
            for path in paths:
                with Path(path).open('rb') as f:
                    while data:=f.read(1<<21):
                        yield data
        seen={}
        for reason,key,offset,size in self.find(stream()):
            if offset+size<=lesson_end and (reason=='lesson' or key.split(':')[0] in SEEN):
                continue
            seen.setdefault((reason,key),(offset,size))
        return seen


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('panel')
    p.add_argument('passages',nargs='+')
    p.add_argument('--gsm')
    p.add_argument('--shown',action='append',default=[])
    p.add_argument('--school',help='for the retention tail only, also exclude every school line and every seen problem')
    args=p.parse_args()
    result=Screen(args.panel,args.gsm,args.shown,args.school).scan(args.passages)
    for (reason,key),(position,size) in sorted(result.items()):
        print(reason,key,position,size,sep='\t')
    if result:
        raise SystemExit(1)
