@fieldwise_init
struct S(Copyable):
    var n: Bool

def f(a: Bool) -> Int:
    return 1

def gi(a: List[Int]) -> Int:
    return 1

def gb(a: List[Bool]) -> Int:
    return 1

def main():
    var s = S(True)
    var b = True
    var x = 1
    var l: List[Int] = [1]
    var bs: List[Bool] = [True]
    print(gb([f([1]) == 1, [x]]))
