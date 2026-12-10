def f(a: A):
    a.m()
    var b: Bool = 5
    print(b)

struct A(Movable):
    var bs: Array[A, 1]

    def m(self):
        pass

def main():
    print(1)
