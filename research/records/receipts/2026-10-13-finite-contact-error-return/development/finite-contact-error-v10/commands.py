import subprocess,time
commands=[['cargo', 'test', '-p', 'holonics', '--lib', 'a_lattice_recorded_resident_lands_total_contact_return_and_continues_the_same_port', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'finite_recorded_columns_enclose_the_exact_oracle_at_every_actual_tick', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'no_score_keeps_the_finite_future_for_a_later_nonzero_station_return', '--', '--nocapture', '--test-threads=4']]
for c in commands:
 s=time.monotonic_ns(); print("stage start "+" ".join(c),flush=True);r=subprocess.call(c); print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True)
 if r: raise SystemExit(r)
