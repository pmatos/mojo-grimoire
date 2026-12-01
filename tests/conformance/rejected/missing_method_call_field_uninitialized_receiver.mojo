@fieldwise_init
struct S(Movable):
    var x: Int

def main():
    var s: S
    print(s.x(1))
