def main():
    var z: Array[Array[List[Int], 1], 1] = [[[1]]]
    ref r = z[0][0][0]
    z[0][0][0] = r
    print(z[0][0])
