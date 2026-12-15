@fieldwise_init
struct A(Movable):
    var b: B

@fieldwise_init
struct B(Movable):
    var a: Array[A, 2]

def h():
    var b: Bool = 6
    print(b)

def main():
    print(1)
