struct B(Movable):
    var as_: Array[A, 1]

def f(a: A):
    a.m()
    var b: Bool = 5
    print(b)

struct A(Movable):
    var bs: Array[Array[B, 1], 1]

    def __deinit__(deinit self):
        pass

    def m(self):
        pass

def main():
    print(1)
