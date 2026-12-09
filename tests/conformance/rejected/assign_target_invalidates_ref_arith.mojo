def main():
    var v: Array[List[Int], 1] = [[1]]
    ref r = v[0][0]
    v[0][0] = r + 1
    print(v[0])
