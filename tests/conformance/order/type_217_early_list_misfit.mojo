@fieldwise_init
struct H(Movable):
    var rs: List[R]

def f():
    print(nope)

@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

def main():
    print(1)
