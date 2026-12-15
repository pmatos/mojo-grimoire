@fieldwise_init
struct A(Movable):
    var b: List[B]

def h():
    var b: Bool = 6
    print(b)

@fieldwise_init
struct B(Movable):
    var f0: A

def main():
    print(1)
