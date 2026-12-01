@fieldwise_init
struct S(Movable):
    var x: Int

def main():
    var s = S(1)
    ref r = s.x()
    print(r)
