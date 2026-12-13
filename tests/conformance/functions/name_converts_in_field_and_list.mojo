@fieldwise_init
struct H(Copyable, Movable):
    var f: def(var Int) thin -> Int


def inc(x: Int) -> Int:
    return x + 1


def main():
    var h = H(inc)
    print(h.f(1))
    var hs: List[def(var Int) thin -> Int] = [inc]
    print(hs[0](2))
