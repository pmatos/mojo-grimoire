@fieldwise_init
struct S(Copyable, Movable):
    var v: Int

def pick(ref a: Int, ref s: S) -> ref [a, s] S:
    return s

def main():
    var k = 7
    var s = S(1)
    ref r = pick(k[0], s)
    r = S(2)
    print(s.v)
