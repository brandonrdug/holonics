from pathlib import Path
import ctypes,os,struct,select,subprocess,sys,time,json
p=Path(__file__).resolve().parent;run=p/'width-candidate-v44';result=run/'BUILD_RESULT.json'
# One event-based continuation: launch the authorized native read immediately
# when its own compiler closes its terminal receipt. No polling or sleep loop.
libc=ctypes.CDLL(None,use_errno=True);fd=libc.inotify_init1(os.O_CLOEXEC);assert fd>=0
wd=libc.inotify_add_watch(fd,os.fsencode(run),0x00000008);assert wd>=0
if not result.exists():
 before=time.monotonic_ns();print('waiting_for_own_build_terminal_event',flush=True)
 readable,_,_=select.select([fd],[],[],180)
 if not readable:raise SystemExit('Compiler terminal event not delivered within original180s guard; no native run launched')
 while not result.exists():
  data=os.read(fd,65536);offset=0
  while offset<len(data):
   _,mask,cookie,length=struct.unpack_from('iIII',data,offset);name=data[offset+16:offset+16+length].rstrip(b'\0');offset+=16+length
   if name==b'BUILD_RESULT.json':break
  if result.exists():break
  remaining=180-(time.monotonic_ns()-before)/10**9
  if remaining<=0:raise SystemExit('No build terminal within original guard')
  readable,_,_=select.select([fd],[],[],remaining)
  if not readable:raise SystemExit('No build terminal within original guard')
os.close(fd)
build=json.loads(result.read_text());assert build['exit']==0,build
print('own_build_pass_launching_exact_candidate_now',flush=True)
sys.exit(subprocess.run(['python3',str(p/'run_width_candidate_v44.py')],cwd=p.parents[1]).returncode)
