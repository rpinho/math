CXX = g++
CXXFLAGS = -std=c++17 -O3 -march=native -pthread -Wall -Wextra

.PHONY: all check upper hunt-run report
all: verify bounds hunt
verify bounds hunt: %: %.cpp graph.hpp
	$(CXX) $(CXXFLAGS) $< -o $@

check: verify
	./verify > verify.log 2>tests.log
	./verify witness_e642_*.txt > replay.log

upper: bounds
	python3 run_bounds.py

hunt-run: hunt
	./hunt 360 5 > hunt.log

report:
	python3 summarize.py
