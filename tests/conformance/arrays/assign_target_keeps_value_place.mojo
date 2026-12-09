def main():
    var v: Array[List[Int], 2] = [[1], [2]]
    v[1][0] = v[0][0]
    var w: List[Int] = [3]
    ref r = w[0]
    w[0] = r
    var a: Array[Int, 1] = [4]
    ref s = a[0]
    a[0] = s
    print(v[1], w, a)
