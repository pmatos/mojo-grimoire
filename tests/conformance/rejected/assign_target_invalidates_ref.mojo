def main():
    var v: Array[List[Int], 1] = [[1]]
    ref r = v[0][0]
    v[0][0] = r
    print(v[0])
