@fieldwise_init
struct S(Movable):
    var x: Int

def take(var s: S):
    pass

def main():
    var s = S(1)
    take(s^)
    print(s.x(1))
