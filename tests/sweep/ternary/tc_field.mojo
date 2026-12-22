@fieldwise_init
struct P(Copyable):
    var o: Optional[Int]


def main():
    var c = True
    var p = P(1 if c else None)
    print(p.o)
    p.o = None if c else 2
    print(p.o)
