import subprocess,time
s=time.monotonic_ns();print("stage start Gate1 exactv10",flush=True);r=subprocess.call(["bash","tools/gate.sh"]);print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True);raise SystemExit(r)
