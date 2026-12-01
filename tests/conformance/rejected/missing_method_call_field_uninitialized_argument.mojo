@fieldwise_init
struct S(Movable):
    var x: Int

def main():
    var s = S(1)
    var k: Int
    print(s.x(k))
