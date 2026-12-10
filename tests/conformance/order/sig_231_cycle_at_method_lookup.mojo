def f(a: A):
    a.m()
    var b: Bool = 5
    print(b)

struct B(Movable):
    var as_: Array[A, 1]

struct A(Movable):
    var bs: Array[B, 1]

    def m(self):
        pass

def main():
    print(1)
