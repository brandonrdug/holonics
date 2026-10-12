import subprocess,time
command=["bash","tools/gate.sh"]
start=time.monotonic_ns();print("stage start "+" ".join(command),flush=True);rc=subprocess.call(command);print("stage exit "+str(rc)+" wall_ns "+str(time.monotonic_ns()-start),flush=True)
raise SystemExit(rc)
