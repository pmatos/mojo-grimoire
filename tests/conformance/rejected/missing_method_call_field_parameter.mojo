@fieldwise_init
struct S(Movable):
    var x: Int

def g(s: S):
    print(s.x(1))

def main():
    g(S(1))
