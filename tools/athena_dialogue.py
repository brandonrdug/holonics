#!/usr/bin/env python3
"""Build a LOCAL native source-END-response-END passage from project conversations.

Only direct human turns and visible assistant text are used; tools, worker prompts,
reasoning, injected repository instructions and system messages are excluded.
The outputs contain private conversation and must remain in the supplied private directory.
No network access or upload occurs. Assistant responses are training material, not truth labels
for mathematics. This passage teaches the interaction form the documentation corpus lacks.
"""
import argparse,glob,hashlib,json,re
from pathlib import Path
from array import array
from datetime import datetime,timezone
import human_messages as hm


def text_blocks(content):
    if isinstance(content,str):return content
    return '\n'.join(b.get('text','') for b in content if isinstance(b,dict) and b.get('type') in ('text','output_text','input_text'))


def pairs_in(path,kind,since):
    pending=None;response=[];stamp=''
    def finish():
        if pending and response:
            return pending,'\n'.join(response)
        return None
    with path.open(encoding='utf-8') as f:
        for line in f:
            try:r=json.loads(line)
            except ValueError:continue
            if kind=='claude':
                role=r.get('type');m=r.get('message',{})
                if role not in ('user','assistant') or r.get('isMeta') or r.get('isCompactSummary'):continue
                if role=='user':
                    entries,_=hm.claude_entries(m.get('content',''),r.get('timestamp',''))
                    direct=[(t,s) for t,h,s in entries if h=='claude' and t>=since]
                    if not direct:continue
                    old=finish()
                    if old:yield old
                    stamp,pending=direct[-1];response=[]
                elif pending:
                    s=text_blocks(m.get('content',[])).strip()
                    if s:response.append(s)
            else:
                if r.get('type')!='response_item':continue
                m=r.get('payload',{})
                if m.get('type')!='message':continue
                role=m.get('role')
                if role=='user':
                    s=hm.codex_text(m.get('content',[])).strip()
                    t=r.get('timestamp','')
                    if not s or t<since:continue
                    old=finish()
                    if old:yield old
                    pending=s;stamp=t;response=[]
                elif role=='assistant' and pending and m.get('channel') not in ('analysis','summary'):
                    s=text_blocks(m.get('content',[])).strip()
                    if s:response.append(s)
        old=finish()
        if old:yield old


def sources(root,since):
    name=re.sub('[^A-Za-z0-9]','-',str(root))
    base=Path.home()/'.claude/projects'
    for directory in [base/name,*base.glob(name+'--*')]:
        if directory.is_dir():
            for p in directory.glob('*.jsonl'):
                if hm.mtime(str(p))>=since:yield p,'claude'
    for p in (Path.home()/'.codex/sessions').glob('**/rollout-*.jsonl'):
        if hm.mtime(str(p))<since:continue
        try:
            first=json.loads(p.open().readline()).get('payload',{})
        except (OSError,ValueError):continue
        if not isinstance(first.get('source'),str):continue
        if (first.get('originator'),first.get('source')) not in hm.CODEX_HUMAN_THREADS:continue
        cwd=first.get('cwd','')
        if cwd==str(root) or cwd.startswith(str(root)+'/.local/wt/'):yield p,'codex'


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('--since',default='2026-10-01');a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    train=[];dev=[];seen=set();stats={'files':0,'pairs':0,'train_pairs':0,'dev_pairs':0,'source_bytes':0,'response_bytes':0}
    for path,kind in sources(Path(hm.ROOT),a.since):
        stats['files']+=1
        held=int(hashlib.sha256(path.name.encode()).hexdigest(),16)%10==0
        for source,response in pairs_in(path,kind,a.since):
            key=hashlib.sha256((source+'\0'+response).encode()).digest()
            if key in seen:continue
            seen.add(key)
            # All source/response bytes are actually supplied by the conversation.
            sb=source.encode();rb=response.encode()
            target=dev if held else train
            target.extend(sb);target.append(256);target.extend(rb);target.append(256)
            stats['pairs']+=1;stats['dev_pairs' if held else 'train_pairs']+=1
            stats['source_bytes']+=len(sb);stats['response_bytes']+=len(rb)
    if not train or not dev:raise SystemExit('Need both training and held conversation families')
    for name,data in [('TRAIN.classes',train),('DEV.classes',dev)]:
        values=array('H',data)
        import sys
        if sys.byteorder=='little':values.byteswap()
        (a.out/name).write_bytes(values.tobytes())
    (a.out/'DEV.roles').write_bytes(bytes([3])*len(dev))
    stats.update(train_classes=len(train),dev_classes=len(dev),since=a.since)
    (a.out/'MANIFEST.json').write_text(json.dumps(stats,indent=2)+'\n')
    print(json.dumps(stats,indent=2))
if __name__=='__main__':main()
