def refarray(var a: Array[Array[Int, 2], 2]) -> ref [a] Int:
    return a[1][0]

def main():
    var a: Array[Array[Int, 2], 2] = [[1,2],[3,4]]
    ref r = refarray(a^)
    a = [[5,6],[7,8]]
    print(r)
