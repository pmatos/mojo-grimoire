def main():
    var i = 0
    while i < 5: break
    var j = 0
    while j < 3:
        j += 1
        if j == 2: continue
        print(j)
    print(i, j)
