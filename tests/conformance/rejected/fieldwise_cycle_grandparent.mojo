@fieldwise_init
struct A(Movable):
    var b: Array[B, 2]

@fieldwise_init
struct B(Movable):
    var c: List[C]

@fieldwise_init
struct C(Movable):
    var a: Array[A, 2]


def main():
    print(1)
