def g(x: Array[A, 1]):
    var b: Bool = 5
    print(b)

struct A(Movable):
    var bs: Array[B, 1]

struct B(Movable):
    var a: Array[A, 1]

def main():
    print(1)
