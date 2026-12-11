struct A(Movable):
    var bs: List[B]


def f():
    var x = 1
    var x = 2
    print(x)


struct B(Nope, Copyable):
    var x: Int


def main():
    print(1)
