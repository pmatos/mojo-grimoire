@fieldwise_init
struct A(Copyable):
    var n: Bool
    var l: List[Int]

def mu(mut a: Int):
    a += 1

def id(b: A) -> ref [b] A:
    return b

def g(b: A):
    mu(id(b))

def main():
    g(A(True, [1]))
