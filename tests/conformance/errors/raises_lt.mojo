@fieldwise_init
struct S(Copyable):
    var n: Int
    def __lt__(self, other: Self) raises -> Bool:
        return True

def main():
    var a = S(2)
    print(a < a)
