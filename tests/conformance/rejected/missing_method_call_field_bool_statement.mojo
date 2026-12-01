@fieldwise_init
struct S(Movable):
    var x: Bool

def main():
    var s = S(True)
    s.x()
