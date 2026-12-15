struct R0(Movable):
    var f0: Array[S0, 2]

def h():
    var b: Bool = True
    print(b)

struct S3(Movable):
    var f0: Array[S0, 2]

struct S0(Movable):
    var f0: Array[S3, 2]

def main():
    print(1)
