import subprocess,time
commands=[['cargo', 'test', '-p', 'holonics', '--test', 'recorded_input', 'completed_free_observer_refusal_and_no_score_cannot_suppress_whole_information_intake', '--', '--nocapture', '--test-threads=4'], ['bash', 'tools/gate.sh']]
for c in commands:
 s=time.monotonic_ns();print("stage start "+" ".join(c),flush=True);r=subprocess.call(c);print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True)
 if r:raise SystemExit(r)
