@fieldwise_init
struct A(Movable):
    var h: Array[H, 2]

struct H(RegisterPassable):
    var y: Array[Y, 2]

@fieldwise_init
struct Y(Movable):
    var a: Array[A, 2]

def h():
    var b: Bool = 6
    print(b)

def main():
    print(1)
