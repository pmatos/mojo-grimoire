struct R0(ImplicitlyCopyable):
    var f0: Array[S0, 2]
    def __init__(out self):
        pass

struct S3(ImplicitlyCopyable):
    var f0: Array[S0, 2]

struct S0(ImplicitlyCopyable):
    var f0: Array[S3, 2]
def main():
    print(1)
