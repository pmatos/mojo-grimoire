@fieldwise_init
struct S(Copyable):
    var n: Bool

def main():
    var x = 1
    var s = S(True)
    var b = True
    var l: List[Int] = [1]
    var y = [True, [1], [x]]
    print(1)
