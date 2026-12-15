struct R0(ImplicitlyCopyable):
    var f0: S0
    def __init__(out self):
        pass

struct S3(Movable):
    var f0: S0

struct S0(Movable):
    var f0: S3
def main():
    print(1)
