@fieldwise_init
struct S(Movable):
    var x: Int

def g(k: Int) -> Int:
    return k

def main():
    var s = S(1)
    print(s.x(g()))
