def pick(ref a: Array[List[Int], 1]) -> ref [a] Array[List[Int], 1]: return a
def h(ref y: Array[List[Int], 1]) -> Int: return len(y[0])
def f(ref v: Array[List[Int], 1]):
    print(v[0][0], h(pick(v)))
def main():
    var v: Array[List[Int], 1] = [[1]]
    f(v)
