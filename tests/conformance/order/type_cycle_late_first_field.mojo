struct R0(Movable):
    var f0: Array[S0, 2]
    var f1: Array[P, 2]
struct P(Movable):
    var f0: Array[Q, 2]
struct Q(Movable):
    var f0: Array[P, 2]
struct S3(Movable):
    var f0: Array[S0, 2]
struct S0(Movable):
    var f0: Array[S3, 2]
def main():
    print(1)
