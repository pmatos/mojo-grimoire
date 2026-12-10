struct B(Movable):
    var as_: Array[A, 1]

struct A(Movable):
    var bs: Array[Array[B, 1], 1]

    def __deinit__(deinit self):
        pass

def g(x: List[A]):
    pass

def f():
    g([])
    var b: Bool = 5
    print(b)

def main():
    print(1)
