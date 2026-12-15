@fieldwise_init
struct A(Movable):
    var bs: List[B]

@fieldwise_init
struct B(Movable):
    var c: C

@fieldwise_init
struct C(Movable):
    var as_: Array[A, 1]

def main():
    print(1)
