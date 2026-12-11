@fieldwise_init
struct S(Copyable):
    var n: Bool

def main():
    var x = 1
    var s = S(True)
    var bs: List[Bool] = [True]
    var b = True
    print(bs == [[1], [x]])
