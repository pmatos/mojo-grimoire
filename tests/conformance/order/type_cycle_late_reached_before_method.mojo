struct R0(Movable):
    var f0: Array[S0, 2]
struct S3(Movable):
    var f0: Array[S0, 2]
    def m(self):
        var b: Bool = 6
        print(b)
struct S0(Movable):
    var f0: Array[S3, 2]
def main():
    print(1)
