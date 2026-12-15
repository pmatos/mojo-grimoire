@fieldwise_init
struct S(Copyable):
    var n: Int
    def __bool__(self) raises -> Bool:
        return True

def main():
    var a = S(2)
    if a: print(1)
