struct A:
    var bs: Array[B, 1]


struct B(Nope):
    var x: Int


def main():
    print(1)
