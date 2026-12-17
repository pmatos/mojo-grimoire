struct A(Movable, Comparable):
    var f0: Array[B, 2]

struct B(Movable):
    var f0: Array[B, 2]

def main():
    print(1)
