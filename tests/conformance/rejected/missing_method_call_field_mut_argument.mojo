@fieldwise_init
struct S(Movable):
    var x: Int

def bump(mut k: Int):
    k += 1

def main():
    var s = S(1)
    bump(s.x())
    print(s.x)
