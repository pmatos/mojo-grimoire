def main():
    var i = 0
    while i < 3:
        i += 1
        var j = 0
        while True:
            j += 1
            if j > i:
                break
            if j == 2:
                continue
            print(i, j)
    print("done")
