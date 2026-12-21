@fieldwise_init
struct S:
    var o: Optional[Int]
    var b: Int


def main():
    var s = S(None, 2)
    var r = S(4, 2)
    print(s.o, r.o)
