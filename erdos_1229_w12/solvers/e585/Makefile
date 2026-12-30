CXX = g++
CXXFLAGS = -std=c++17 -O3 -march=native -pthread -Wall -Wextra
all: check search ladder bound15 hubs audit
%: %.cpp graph.hpp exact.hpp certificate.hpp canonical.hpp
	$(CXX) $(CXXFLAGS) $< -o $@
proof: ladder bound15
	./ladder 10 > ladder.log
	./ladder 12 deep > deep.log
	./bound15 level14.g6 deep13.g6 deep15.g6 < level13.g6 > bound16.log
	cat bound16.log
.PHONY: all proof
