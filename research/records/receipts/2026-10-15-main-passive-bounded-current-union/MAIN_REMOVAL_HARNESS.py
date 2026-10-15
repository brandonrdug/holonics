"""Conservative baseline-to-snapshot removal review, not a semantic proof.

Require all baseline compiler/fixture inputs, every baseline Rust function name
(except the explicit capture-control rename), module declarations, public
reexport identifiers and CLI flags. Emit every deleted hunk for owner review.
This catches the historical old-V8 passive rollback before any compilation.
"""
from pathlib import Path
import subprocess,json,hashlib,re,difflib,sys
RENAMES={'crates/holonics/tests/reached_mode_construction.rs':{'construction_keeps_native_open_handle_guards_and_refuses_corruption_or_conflicting_bases':'construction_captures_current_requests_and_refuses_corruption_or_conflicting_bases'}}
BASE='bc08348fec528126ed06218ee3cca5f920e9c0a5'
def identifiers(text):
 return set(re.findall(r'\bfn\s+([A-Za-z_]\w*)\s*(?:<|\()',text))
def mods(text):return set(re.findall(r'\bmod\s+(\w+)\s*;',text))
def exports(text):
 rows=re.findall(r'\bpub(?:\([^)]*\))?\s+use\s+([\s\S]*?);',text)
 return set(re.findall(r'\b[A-Za-z_]\w*\b',' '.join(rows)))
def verify(root,main_manifest):
 missing=[];deleted=[];changed=[]
 for name,expected in main_manifest.items():
  q=subprocess.run(['git','show',BASE+':'+name],capture_output=True);assert q.returncode==0
  old=q.stdout;assert hashlib.sha256(old).hexdigest()==expected
  path=root/name
  if not path.is_file():missing.append({'path':name,'kind':'baseline input omitted'});continue
  new=path.read_bytes()
  if new==old:continue
  changed.append(name)
  if name.endswith('.rs'):
   before=old.decode();after=new.decode()
   allowed=RENAMES.get(name,{})
   for f in sorted(identifiers(before)-identifiers(after)):
    if f in allowed and allowed[f] in identifiers(after):continue
    missing.append({'path':name,'kind':'baseline Rust function omitted','name':f})
   for m in sorted(mods(before)-mods(after)):missing.append({'path':name,'kind':'baseline module declaration omitted','name':m})
   if name=='crates/holonics/src/hnn/reference.rs':
    for e in sorted(exports(before)-exports(after)):missing.append({'path':name,'kind':'baseline public export identifier omitted','name':e})
   if name=='crates/holonics/examples/athena_precision_stream.rs':
    # Body-level regression found by full deleted-hunk review, beyond API names.
    normalized=lambda t:re.sub(r'\s+','',t)
    required=[('native carry warm parity','||resident.carried()!=fork.carried()'),('complete later construction parity','ifreference.continuing_construction(&resident,field.sources()[0])?!=reference.continuing_construction(&fork,field.sources()[0])?'),('complete parity receipt','complete_cold_construction_later_native_current_carry_family_parity=PASS')]
    for label,fragment in required:
     assert fragment in normalized(before),label
     if fragment not in normalized(after):missing.append({'path':name,'kind':'baseline CLI body check omitted','name':label})
    flags=lambda t:set(re.findall(r'--[a-z][a-z-]*',t))
    for flag in sorted(flags(before)-flags(after)):missing.append({'path':name,'kind':'baseline CLI flag omitted','name':flag})
  diff=list(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),fromfile='a/'+name,tofile='b/'+name))
  hunks=[];h=[]
  for l in diff:
   if l.startswith('@@'):
    if h and any(x.startswith('-')and not x.startswith('---')for x in h):hunks.append(''.join(h))
    h=[l]
   elif h:h.append(l)
  if h and any(x.startswith('-')and not x.startswith('---')for x in h):hunks.append(''.join(h))
  if hunks:deleted.append({'path':name,'hunks':hunks})
 return dict(complete=not missing,base_git=BASE,baseline_inputs=len(main_manifest),changed_baseline_inputs=changed,missing_baseline_capabilities=missing,deleted_hunks_for_owner_review=deleted,limit='Static baseline preservation checks only. Every deleted hunk requires recorded source-owner review; runtime controls and Gate remain separate evidence. No primary/GPU/usefulness grade.')
if __name__=='__main__':
 run=Path(sys.argv[1]).resolve();main=json.loads(Path(sys.argv[2]).read_text());r=verify(run/'source',main)
 r['source_sha256']=hashlib.sha256((run/'SOURCE.json').read_bytes()).hexdigest()if(run/'SOURCE.json').exists()else None
 (run/'MAIN_REMOVAL_REVIEW.json').write_text(json.dumps(r,indent=2)+'\n')
 print(json.dumps({k:v for k,v in r.items()if k!='deleted_hunks_for_owner_review'}));sys.exit(0 if r['complete']else 1)
