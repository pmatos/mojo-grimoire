def main():
    var v: Array[List[Int], 2] = [[1], [2]]
    ref r = v[0][0]
    v[1][0] = r
    print(v[1])
