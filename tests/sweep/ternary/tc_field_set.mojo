@fieldwise_init
struct P(Copyable):
    var o: Optional[Int]
    var l: List[Int]


def main():
    var c = True
    var p = P(1, [1])
    p.o = None if c else 2
    print(p.o)
    p.l = [] if c else [2]
    print(p.l)
